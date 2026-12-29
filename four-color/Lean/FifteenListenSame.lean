import FifteenListenRecover

/-!
只看原表及第 3、4、8 号内边分别加一点，每次只问六种真实接线。它们回答一样等价于两份点表在任意长的未来都无法区别。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}

def short : List (Nat → P) := [bare,tick 3,tick 4,tick 8]
def Brief (d b : Nat → P) :=
  ∀ u ∈ short, ∀ q ∈ Listen.six, version (add d u) q = version (add b u) q

theorem no_move (d : Nat → P) : add d bare = d := by
  funext e
  exact zp (d e)

theorem same_panel (p : Brief d b) : panel d=panel b := by
  have h (u) (m : u∈short) : sealed (add d u)=sealed (add b u) := identified (p u m)
  have a := h bare List.mem_cons_self
  rw [no_move,no_move] at a
  rw [panel,panel,a,h (tick 3) (by simp [short]),h (tick 4) (by simp [short]),
    h (tick 8) (by simp [short])]

theorem recoverable (p : Brief d b) : save d=save b := by
  have t := congrArg recover (same_panel p)
  rwa [measures,measures,recovered,recovered] at t

theorem brief (a : All d b) : Brief d b := by
  intro u _ q _
  rw [recorded,recorded,a]

theorem all_iff (d b : Nat → P) : All d b ↔ save d=save b :=
  ⟨fun a => recoverable (brief a),future⟩

theorem short_iff (d b : Nat → P) : Brief d b ↔ All d b :=
  ⟨fun a => future (recoverable a),brief⟩

theorem witness (p : save d≠save b) :
    ∃ u ∈ short, ∃ q ∈ Listen.six, version (add d u) q ≠ version (add b u) q := by
  apply Classical.byContradiction
  intro h
  apply p
  apply recoverable
  intro u hu q hq
  exact Classical.byContradiction fun v => h ⟨u,hu,q,hq,v⟩

def play (d : Nat → P) : List (Nat → P) → (Nat → P)
  | [] => d
  | u :: us => play (add d u) us

theorem replay (p : Brief d b) (us : List (Nat → P)) (q : Star P) :
    readout (play d us) q = readout (play b us) q := by
  induction us generalizing d b with
  | nil =>
    have g := (short_iff _ _).mp p bare q
    rw [no_move,no_move] at g
    exact g
  | cons u us ih =>
    have e : save (add d u) = save (add b u) := by rw [moves,moves,recoverable p]
    exact ih (brief (future e))

end Xinghan.Marked.Listen
