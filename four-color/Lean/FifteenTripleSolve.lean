import FifteenTriplePair

/-!
已知一处三线切口时，从两侧的三端口表与三根共用边直接启动。成功返回全图最少点数的原始放法，失败保证所有点表的读数都为零。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

open Mode Branch

variable {w : Row E → Q} {x y : Card E}

def splice (s t : List E) (f g : List (Star E)) (v : Star E) : Option (E → P) :=
  match report v (poolOpen f v), report v (poolOpen g v) with
  | some (x,x'),some (y,y') => some (selectPair v s t x x' y y')
  | _,_ => none

def Answer (f : List (Star E)) : Option (E → P) → Prop
  | none => ∀ d, score f d=0
  | some d => Cheapest f d

theorem splice_spec (p : Join s t f g v) : Answer (f++g) (splice s t f g v) := by
  have l := report_spec p.left
  have r := report_spec p.right
  unfold splice
  cases a : report v (poolOpen f v) with
  | none =>
    rw [a] at l
    intro d
    exact Classical.byContradiction fun h => (needed p h).1 (l d)
  | some x =>
    obtain ⟨x,x'⟩ := x
    rw [a] at l
    cases b : report v (poolOpen g v) with
    | none =>
      rw [b] at r
      intro d
      exact Classical.byContradiction fun h => (needed p h).2 (r d)
    | some y =>
      obtain ⟨y,y'⟩ := y
      rw [b] at r
      exact two_enough p l r

omit [DecidableEq E] in
theorem Patch.reorder (p : Patch s f v) (u : t.Perm s) : Patch t f v := by
  refine ⟨(u.symm.append_right _).nodup p.clean,?_⟩
  exact p.counts.trans ((u.symm.append u.symm).append_right _)

def insideEdges (f : List (Star E)) (v : Star E) := closed (watch f v)

/-- Both halves are processed independently. No interior labels, photos or colors as input. -/
def cutSolve (f g : List (Star E)) (v : Star E) :=
  splice (insideEdges f v) (insideEdges g v) f g v

theorem solves (p : Join s t f g v) : Answer (f++g) (cutSolve f g v) := by
  have l := (setup p.left).2.2
  have r := (setup p.right).2.2
  refine splice_spec ⟨p.left.reorder l,p.right.reorder r,?_⟩
  exact fun x h m => p.apart x (l.mem_iff.mp h) (r.mem_iff.mp m)

theorem verified (p : Join s t f g v) :
    (∃ d, cutSolve f g v = some d ∧ Cheapest (f++g) d) ↔ ∃ c, Proper (f++g) c := by
  rw [← marked_iff _ (names_nodup _) (f++g) (names_cover _)]
  have u := solves p
  cases a : cutSolve f g v with
  | none =>
    rw [a] at u
    constructor
    · rintro ⟨_,h,_⟩; cases h
    rintro ⟨d,h⟩; exact (h (u d)).elim
  | some d =>
    rw [a] at u
    have w : Cheapest (f++g) d := u
    exact ⟨fun _ => ⟨d,fun z => one_nz (w.1.symm.trans z)⟩,fun _ => ⟨d,rfl,w⟩⟩

end Xinghan.Marked.Triple
