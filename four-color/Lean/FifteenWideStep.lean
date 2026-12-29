import FifteenWideCheck

/-!
只要求相关的那几行避开后续空盘。其余行可以任意交叠、共享变量。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}
variable {p : Layout S} {le : S → S → Bool} {h : List (List S)}

omit [DecidableEq S] in
theorem keep (u : used s ls) (t : List S) : used (t++s) ls :=
  fun _ m _ j => List.mem_append_right _ (u _ m _ j)

omit [DecidableEq S] in
theorem lit_of (u : used s ls) (o : ∀ i ∈ s, 0 < d i) : Lit d ls :=
  fun _ m _ j => o _ (u _ m _ j)

def admissible (le : S → S → Bool) (t s : List S) (ls : List (List S)) (p : Layout S) :=
  checkRows s (p.q::p.a) && checkRows s p.b && checkRows (p.x::(t++s)) p.h &&
  same le ls p.before

theorem step_exact (n : (p.x::(t++s)).Nodup) (u : used (p.x::(t++s)) ls)
    (j : admissible le t s ls p = true) (r : Exact t s p.after h) :
    Exact (p.x::t) s ls h := by
  simp only [admissible,Bool.and_eq_true,checkRows_iff] at j
  obtain ⟨⟨⟨⟨ca,ua⟩,⟨cb,ub⟩⟩,⟨ch,uh⟩⟩,y⟩ := j
  have len : ls.length = p.after.length + 2 :=
    (same_length y).trans (shorter_length p.x p.q p.a p.b p.h)
  refine ⟨n,u,r.cols,r.clean,?_,?_⟩
  · rw [len,r.count,List.length_cons]
    omega
  intro d z o e
  obtain ⟨f,b⟩ := List.nodup_cons.mp n
  rw [List.cons_append] at e ⊢
  have g : degreeZero (p.x::(t++s)) p.before d := by
    rw [degreeZero,← same_length y]
    exact e
  have k := shorten_local f b (z _ List.mem_cons_self)
    (lit_of ua o) (lit_of ub o) (keep ua t) (keep ub t) uh ca cb ch g
  have e' : degreeZero (t++s) p.after d := (shorter_degree (z _ List.mem_cons_self)).mp g
  rw [same_value y]
  exact k.trans (r.value _ (fun _ m => z _ (List.mem_cons_of_mem _ m)) o e')

theorem step_output (j : admissible le t s ls p = true) :
    Clean p.after ∧ used (t++s) p.after := by
  simp only [admissible,Bool.and_eq_true,checkRows_iff] at j
  obtain ⟨⟨⟨⟨_,ua⟩,⟨cb,ub⟩⟩,⟨ch,uh⟩⟩,_⟩ := j
  exact ⟨shorter_clean _ _ _ cb ch,shorter_used (keep ua t) (keep ub t) uh ch⟩

end Xinghan.Marked.Wide
