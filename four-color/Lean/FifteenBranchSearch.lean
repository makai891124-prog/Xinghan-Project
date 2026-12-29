import FifteenBranchExpand

/-!
输出一份总点数全局最少的非零标记，或报告所有标记都为零。
适用于任意有限三端口表。定理没有声称平面无桥时第二个分支不可能。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}
variable {fs : List (Star E)}

def survivors (fs : List (Star E)) := walk [] [bare] (order fs)

theorem guarantee (fs : List (Star E)) : Enough (order fs) (survivors fs) := by
  have u : (closed (order fs)).Nodup := by rw [(schedule fs).2.2]; exact names_nodup _
  exact through_all (q := order fs) initial u

theorem witness (v : score fs d ≠ 0) :
    ∃ b ∈ survivors fs, mass (names fs) b ≤ mass (names fs) d ∧ score fs b ≠ 0 := by
  rw [← exact_score] at v
  obtain ⟨b,m,k,w⟩ := guarantee fs d _ (get_linear bare) v
  rw [(schedule fs).2.2] at k
  rw [exact_score] at w
  exact ⟨b,m,k,w⟩

def last (fs : List (Star E)) :=
  pivot bare ((survivors fs).map (candidate (order fs)))

/-- No legal assignment, matching, elimination width or dot budget as an input. -/
def solve (fs : List (Star E)) : Option (E → P) := (last fs).map Entry.tag

theorem fail (h : solve fs = none) (d : E → P) : score fs d = 0 := by
  by_cases v : score fs d = 0
  · exact v
  obtain ⟨b,m,_,w⟩ := witness v
  have u : last fs = none := by simpa only [solve,Option.map_eq_none_iff] using h
  have r : candidate (order fs) b ∈ (survivors fs).map (candidate (order fs)) :=
    List.mem_map_of_mem m
  have z : current (order fs) b bare = 0 := pivot_none u _ r
  rw [exact_score] at z
  exact (w z).elim

theorem cheapest (h : solve fs = some d) : Cheapest fs d := by
  unfold solve at h
  cases v : last fs with
  | none => simp [v] at h
  | some a =>
    rw [v] at h
    have eq : a.tag = d := Option.some.inj h
    obtain ⟨m,t,u⟩ := pivot_ready v
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    change b = d at eq
    subst b
    change current (order fs) d bare ≠ 0 at t
    rw [exact_score] at t
    refine ⟨(bit_ne (Z_bit _ (names_nodup fs) _ (names_cover fs) _)).mp t,?_⟩
    intro r hr
    obtain ⟨s,ms,k,w⟩ := witness hr
    rw [← exact_score] at w
    have ms' : candidate (order fs) s ∈ (survivors fs).map (candidate (order fs)) :=
      List.mem_map_of_mem ms
    have le : mass (closed (order fs)) d ≤ mass (closed (order fs)) s := u _ ms' w
    rw [(schedule fs).2.2] at le
    exact Nat.le_trans le k

theorem solves_exactly (fs : List (Star E)) :
    (∃ d, solve fs = some d ∧ Cheapest fs d) ↔ ∃ c, Proper fs c := by
  rw [← marked_iff _ (names_nodup fs) fs (names_cover fs)]
  constructor
  · rintro ⟨d,_,h⟩
    exact ⟨d,(bit_ne (Z_bit _ (names_nodup fs) _ (names_cover fs) _)).mpr h.1⟩
  rintro ⟨b,t⟩
  cases v : solve fs with
  | none => exact (t (fail v b)).elim
  | some d => exact ⟨d,rfl,cheapest v⟩

end Xinghan.Marked.Branch
