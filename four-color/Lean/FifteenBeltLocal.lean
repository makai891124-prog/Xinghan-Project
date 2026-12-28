import FifteenBeltLight

/-!
逐条核对带状三角网。把盘变量代回面上，拉链因子都不为零的
任意一组值都能使每一条实际边两侧的面异值。变量先由放点构造决定。
-/

namespace Xinghan.Marked.Belt
open Q Place

/-- Start at the south pole and move up. On going up one level the new index is
    the old one or the next one. Horizontal orientation is clockwise. -/
inductive Forward (n : Nat) : Place → Place → Prop
  | bottom (i) : Forward n south (ring 0 i)
  | top (i) : Forward n (ring n i) north
  | along {t} (h : t ≤ n) (i) : Forward n (ring t i) (ring t (clockwise i))
  | step {t i j} (h : t+1 ≤ n) (d : j = i ∨ j = clockwise i) :
      Forward n (ring t i) (ring (t+1) j)

def meets (n : Nat) (x y : Place) := Forward n x y ∨ Forward n y x

theorem ends {n : Nat} {x y : Place} (h : meets n x y) :
    valid n x ∧ valid n y ∧ close n x y := by
  rcases h with h|h <;> cases h <;> simp [close,height,valid] <;> omega

theorem on_row (c j : Sector) :
    let x := offset c j
    let y := offset c (clockwise j)
    (x = [] ∧ (y = U ∨ y = V)) ∨ (y = [] ∧ (x = U ∨ x = V)) := by
  revert c j
  decide

theorem in_strip (c i j r : Sector) (h : j = i ∨ j = clockwise i)
    (m : r = c ∨ r = clockwise c) :
    offset c i = offset r j ∨ offset c i = [] ∨ offset r j = [] := by
  revert c i j r
  decide

theorem one_of_three (c i : Sector) :
    offset c i = [] ∨ offset c i = U ∨ offset c i = V := by
  unfold offset; split
  · exact .inr (.inl rfl)
  split
  · exact .inr (.inr rfl)
  exact .inl rfl

theorem retained {p : Bool} {b : Sector} {r t : Nat} {l : Sheet} (m : r ≤ t)
    (e : l ∈ bands p b r) : l ∈ bands p b t := by
  induction t with
  | zero => rwa [show r = 0 by omega] at e
  | succ t ih =>
    by_cases k : r = t+1
    · rwa [k] at e
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih (by omega)))

variable {n : Nat} {b : Sector} {c : Nat → P}

def live (n : Nat) (b : Sector) (c : Nat → P) := gates (bands (phase n 0) b n) c ≠ 0

theorem from_cube (h : live n b c) {l : Sheet} (u : l ∈ zips) : wire l c ≠ 0 :=
  gate_member h (retained (Nat.zero_le n) (List.mem_append_left _ u))

theorem sum_ne {x y : Q} : x+y ≠ 0 ↔ x ≠ y := not_congr (add_eq_dark _ _)

theorem south_diff (h : live n b c) (r i : Sector) : wire S c ≠ wire (offset r i) c := by
  rw [← sum_ne]
  rcases one_of_three r i with e|e|e
  · rw [e,wire,add0]; exact usable_live h (l:=S) (by simp [usable,S])
  · rw [e,plusQ,← wire_join]; exact from_cube h (by decide)
  rw [e,← wire_join,← cancel_wire]; exact usable_live h (by simp [usable,S,V,cancelSeeds,toggleSeed])

theorem skip (h : live n b c) {t : Nat} (k : t ≤ n) {f : Sheet}
    (a : f = [] ∨ f = U ∨ f = V) : wire (gap t ++ f) c ≠ 0 := by
  cases t with
  | zero =>
    rcases a with rfl|rfl|rfl
    · exact from_cube h (by decide)
    · rw [← cancel_wire]; exact usable_live h (by simp [usable,gap,D,U,cancelSeeds,toggleSeed])
    have e : wire (gap 0 ++ V) c = wire [0,1,2,3] c := by
      simp only [gap,D,V,List.cons_append,List.nil_append,wire,add0]
      rw [plusQ (exp (c 3)),assocQ]
    rw [e]
    exact from_cube h (by decide)
  | succ t =>
    rcases a with rfl|rfl|rfl
    · rw [gap,List.append_nil,wire,wire,add0]; exact exp_nz _
    · exact gate_member h (retained k List.mem_cons_self)
    exact gate_member h (retained k (List.mem_cons_of_mem _ List.mem_cons_self))

theorem shared_left (x y z : Q) : x+y ≠ x+z ↔ y ≠ z := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;>
    rcases z with _|(_|_|_) <;> decide

theorem along_diff (h : live n b c) (r i : Sector) :
    wire (offset r i) c ≠ wire (offset r (clockwise i)) c := by
  have u : wire U c ≠ 0 := usable_live h (by simp [usable,U])
  have v : wire V c ≠ 0 := from_cube h (by decide)
  rcases on_row r i with ⟨x,y|y⟩|⟨x,y|y⟩ <;> rw [x,y,wire] <;> first
    | exact u
    | exact v
    | exact Ne.symm u
    | exact Ne.symm v

theorem forward_diff (h : live n b c) {x y : Place} (v : Forward n x y) :
    wire (chart n b x) c ≠ wire (chart n b y) c := by
  cases v with
  | bottom i =>
    simp only [chart,atRing,center,List.nil_append]
    exact south_diff h _ _
  | top i =>
    rw [chart,chart,atRing,center,wire_join,wire_join,shared_left,ne_comm,
      ← sum_ne,← wire_join]
    exact skip h (Nat.le_refl _) (one_of_three ..)
  | along _ i =>
    rw [chart,chart,atRing,atRing,wire_join,wire_join,shared_left]
    exact along_diff h _ _
  | @step t i j u m =>
    simp only [chart,atRing,center,wire_join]
    rw [assocQ,shared_left]
    have z : wire (gap t) c ≠ 0 := by
      simpa using skip h (t:=t) (by omega) (f:=[]) (.inl rfl)
    rcases in_strip _ _ _ _ m (moves n b t) with r|r|r
    · rw [r,plusQ (wire (gap t) c)]
      intro e
      exact (shared_left _ _ _).mpr (Ne.symm z) ((add0 _).trans e)
    · rw [r,wire,ne_comm,← wire_join]
      exact skip h (by omega) (one_of_three ..)
    rw [r,wire,add0,ne_comm,← sum_ne,← wire_join]
    exact skip h (by omega) (one_of_three ..)

theorem all_real_edges (h : live n b c) {x y : Place} (v : meets n x y) :
    wire (pair n b x y) c ≠ 0 := by
  rw [pair,wire_join,sum_ne]
  exact v.elim (forward_diff h) (fun t => Ne.symm (forward_diff h t))

end Xinghan.Marked.Belt
