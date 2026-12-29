import FifteenBranchPrune

/-!
只存当前截面和候选。每道门后重新收缩一次，不重算更早的顶点。
若每个边名只封一次，更新出的标签、费用、整行读数均与从开头重算相同。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}
variable {s : List E} {D : Type} {rows : List (Entry D (E → P))} {c : E → P}
variable {a : Op E}

theorem child_eq (u : (closed (p++[a])).Nodup) (m : d ∈ children a b) :
    ∀ y ∈ closed p, d y = b y := by
  intro y hy
  rw [closed_append] at u
  cases a with
  | gate v =>
    have t : d = b := List.mem_singleton.mp m
    rw [t]
  | close x =>
    have h : y ≠ x := (List.nodup_append.mp u).2.2 _ hy _ List.mem_cons_self
    simp [children] at m
    rcases m with rfl|rfl|rfl <;> exact put_off h _ _

def entry (s : List E) (a : Op E) (e : Card E) (d : E → P) : Card E :=
  frozen d (e.cost + mass (closed [a]) d) (store (move a s) (applyOp a d e.row))

def birth (s : List E) (a : Op E) (e : Card E) : List (Card E) :=
  (children a e.tag).map (entry s a e)

theorem entry_eq (u : (closed (p++[a])).Nodup) (m : d ∈ children a b) :
    entry (front p) a (candidate p b) d = candidate (p++[a]) d := by
  have eq := child_eq u m
  have c : current p d = current p b := run_agree eq _
  have h := single a d (locality p b)
  simp only [entry,frozen_cache,candidate,exact_cache h,closed_append,cost_right,cost_same eq,now,c]

theorem birth_eq (u : (closed (p++[a])).Nodup) (tags : List (E → P)) :
    (tags.map (candidate p)).flatMap (birth (front p) a) =
      (tags.flatMap (children a)).map (candidate (p++[a])) := by
  induction tags with
  | nil => rfl
  | cons b tags ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,ih]
    apply congrArg (fun t => t ++ _)
    apply List.map_congr_left
    intro d m
    exact entry_eq u m

theorem move_cut (p : List (Op E)) (s : List E) (a : Op E) :
    cut (p++[a]) s = move a (cut p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons b p ih => exact ih _

def advance (s : List E) (a : Op E) (rs : List (Card E)) :=
  trim (move a s) (rs.flatMap (birth s a))

theorem advance_eq (u : (closed (p++[a])).Nodup) (tags : List (E → P)) :
    advance (front p) a (tags.map (candidate p)) =
      (next p a tags).map (candidate (p++[a])) := by
  have eq : front (p++[a]) = move a (front p) := move_cut _ _ _
  rw [advance,birth_eq u,← eq,exact_trim]
  rfl

end Xinghan.Marked.Branch
