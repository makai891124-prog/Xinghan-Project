import FifteenListenMove

/-!
从四张外部表直接还原五个指数。原来的读数若为零，3 号内边加一点后的值一定非零，照样能取回总余数。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}

def amplitude : Mode → Q
  | off => 0
  | live _ i => exp i

def residue : Mode → P
  | off => .z
  | live r _ => r

theorem query_value (x : State) : amplitude (answer x) = sound x := by
  rw [answer]
  cases sound x <;> rfl

theorem query_total (x : State) (a : sound x ≠ 0) : residue (answer x)=x.total := by
  rw [answer,← exp_unpack a]
  rfl

structure Trace where
  plain : Mode
  left : Mode
  middle : Mode
  right : Mode
  deriving DecidableEq, Repr

def probe (x : State) : Trace :=
  ⟨answer x,answer (merge x (save (tick 3))),
    answer (merge x (save (tick 4))),answer (merge x (save (tick 8)))⟩

def totalOf (u : Trace) :=
  if amplitude u.plain = 0 then residue u.left + P.b else residue u.plain

theorem get_total (x : State) : totalOf (probe x) = x.total := by
  simp only [totalOf,probe,query_value]
  split
  next h =>
    have k := isolate1 x
    rw [h,mul0,add0] at k
    have ok : sound (merge x (save (tick 3)))≠0 := fun m => exp_nz _ (k.symm.trans m)
    rw [query_total _ ok,three_steps.1]
    exact (assocp x.total .a .b).trans (zp x.total)
  next h => exact query_total _ h

def recover (u : Trace) : State :=
  let w := amplitude u.plain
  let l := amplitude u.left + exp .a * w
  let m := exp .b * (amplitude u.middle + w)
  let r := exp .a * (amplitude u.right + w)
  ⟨totalOf u,unpack (w + (l+(m+r))),unpack l,unpack m,unpack r⟩

theorem recovered (x : State) : recover (probe x) = x := by
  have h : totalOf (probe x) = x.total := get_total x
  have l : exp .b * exp .a = 1 := rfl
  have r : exp .a * exp .b = 1 := rfl
  unfold recover
  rw [h]
  simp only [probe,query_value,isolate1,isolate2,isolate3,← massoc,l,r,one_mul]
  unfold sound
  rw [assocQ,doubleQ,add0]
  rfl

def panel (d : Nat → P) : Trace :=
  ⟨sealed d,sealed (add d (tick 3)),sealed (add d (tick 4)),sealed (add d (tick 8))⟩

theorem measures (d : Nat → P) : panel d = probe (save d) := by
  simp only [panel,summary_eq,moves,probe]

end Xinghan.Marked.Listen
