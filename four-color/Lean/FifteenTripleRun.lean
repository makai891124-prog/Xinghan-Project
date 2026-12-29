import FifteenTripleOpen

/-!
一般切口的逐步消元得出原始部分和。筛出的同一批内部候选可应付任何后续线性提问，费用只数真正封好的边。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}
variable {p q : List (Branch.Op E)} {x : E}

open Mode Branch

theorem irrelevant (u : x ∉ names f) (c : E → P) (i : P) :
    test f c = test f (put x i c) := by
  have z (e : E) (m : e ∈ names f) : c e = put x i c e :=
    (put_off (fun h : e=x => u (h ▸ m)) _ _).symm
  exact test_same ⟨proper_agrees (names_cover f) z,
    proper_agrees (names_cover f) (fun e m => (z e m).symm)⟩

theorem forward_run (h : Forward p) (d : E → P) (r : Row E) :
    run p d r = part (closed p) (fun u => test (Branch.gates p) u * r u) d := by
  induction p generalizing r with
  | nil =>
    rw [closed,part_nil]
    exact funext fun u => (one_mul (r u)).symm
  | cons o p ih =>
    cases o with
    | gate v =>
      simp only [run,ih h,applyOp,closed,Branch.gates,multiply v (Branch.gates p),massoc]
    | close x =>
      rw [Forward] at h
      rw [run,ih h.2,closed,Branch.gates]
      funext c
      rw [part_cons]
      have a (u : E → P) :
          test (Branch.gates p) u * applyOp (.close x) d r u =
          step (d x) (test (Branch.gates p) (put x .z u) * r (put x .z u))
            (test (Branch.gates p) (put x .a u) * r (put x .a u))
            (test (Branch.gates p) (put x .b u) * r (put x .b u)) := by
        rw [← irrelevant h.1,← irrelevant h.1,← irrelevant h.1,applyOp,step_scale]
      simp only [a,part,step,read_add,read_scale]

theorem part_order (a : s.Perm t) (r : Row E) (d : E → P) : part s r d = part t r d := by
  have k (u c : E → P) : mix s u c = mix t u c := by
    funext i; simp only [mix,a.mem_iff]
  funext c
  simp only [part,k,Twig.read_perm a]

theorem current_eq (h : Patch s f v) (d : E → P) :
    current (watch f v) d = part s (test f) d := by
  obtain ⟨fw,m,u⟩ := setup h
  simp only [current,forward_run fw,m,start,mul1,part_order u]

def poolOpen (f : List (Star E)) (v : Star E) :=
  stream [] [⟨bare,0,start⟩] (watch f v)

theorem stored (h : Patch s f v) :
    poolOpen f v = (walk [] [bare] (watch f v)).map (candidate (watch f v)) := by
  have u : (closed (watch f v)).Nodup := (setup h).2.2.symm.nodup h.nodup
  exact exact_stream (p := []) (q := watch f v) u [bare]

theorem retained_open (h : Patch s f v) :
    Enough (watch f v) (walk [] [bare] (watch f v)) :=
  through_all (p := []) (q := watch f v) initial ((setup h).2.2.symm.nodup h.nodup)

end Xinghan.Marked.Triple
