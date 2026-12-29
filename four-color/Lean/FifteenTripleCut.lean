import FifteenDiamondAll
import FifteenSpectral
import FifteenWideMatch

/-!
切出三条真实边。每条内部边在端口表中出现两次，同一个变量抵消自己。三根外线必须同过一个顶点。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

def legs (v : Star E) := [v.1,v.2.1,v.2.2]

/-- Three actual external edges occur once, all internal names twice. -/
structure Patch (s : List E) (f : List (Star E)) (v : Star E) : Prop where
  clean : (s ++ legs v).Nodup
  counts : (edges f).Perm (s ++ s ++ legs v)

omit [DecidableEq E] in
theorem charged_zero (p : Proper f c) : wire (edges f) c = 0 := by
  induction f with
  | nil => rfl
  | cons u f ih =>
    obtain ⟨x,y,z⟩ := u
    obtain ⟨ok,more⟩ := (proper_cons _ _ _).mp p
    simp only [edges,wire,ih more,add0]
    rw [← assocQ]
    exact ok

omit [DecidableEq E] in
theorem exits (p : Patch s f v) (u : Proper f c) : passes v c := by
  have h := charged_zero u
  rw [Wide.perm_wire p.counts,wire_join,wire_join,doubleQ,zero_add] at h
  simpa only [passes,legs,wire,add0,← assocQ] using h

omit [DecidableEq E] in
theorem Patch.nodup (p : Patch s f v) : s.Nodup := (List.nodup_append.mp p.clean).1

omit [DecidableEq E] in
theorem Patch.outside (p : Patch s f v) {x : E} (m : x ∈ legs v) : x ∉ s :=
  fun h => (List.nodup_append.mp p.clean).2.2 x h x m rfl

omit [DecidableEq E] in
theorem Patch.separate (p : Patch s f v) : (legs v).Nodup :=
  (List.nodup_append.mp p.clean).2.1

theorem Patch.names_iff (p : Patch s f v) (x : E) :
    x ∈ names f ↔ x ∈ s ∨ x ∈ legs v := by
  rw [names,mem_dedup,p.counts.mem_iff,List.mem_append,List.mem_append,or_self]

theorem Patch.test_on (p : Patch s f v) (a : ∀ x ∈ s ++ legs v, c x = b x) :
    test f c = test f b := by
  have e : ∀ x ∈ names f, c x=b x := by
    intro x hx; exact a x (List.mem_append.mpr ((p.names_iff x).mp hx))
  exact test_same ⟨proper_agrees (names_cover f) e,
    proper_agrees (names_cover f) (fun x m => (e x m).symm)⟩

theorem Patch.same (p : Patch s f v) (a : ∀ x ∈ legs v, c x=b x) :
    part s (test f) d c = part s (test f) d b := by
  unfold part
  apply congrArg (fun r => read s r d)
  funext u
  apply p.test_on
  intro x m
  rcases List.mem_append.mp m with m|m
  · simp [mix,m]
  simp [mix,p.outside m,a x m]

theorem Patch.blocked (p : Patch s f v) (h : ¬passes v c) :
    part s (test f) d c = 0 := by
  have eq : (fun b => test f (mix s b c)) = fun _ => 0 := by
    funext u
    apply test_bad
    intro ok
    have q := exits p ok
    apply h
    simpa only [passes,mix,ite_eq_right (p.outside (by simp [legs] : v.1 ∈ legs v)),
      ite_eq_right (p.outside (by simp [legs] : v.2.1 ∈ legs v)),
      ite_eq_right (p.outside (by simp [legs] : v.2.2 ∈ legs v))] using q
  rw [part,eq,read_zero]

end Xinghan.Marked.Triple
