import FifteenExchangeSignal
import FifteenDASDistOps
import FifteenDASMobius

/-!
把星汉的二进制读数接到 DAS 的区别、方向符号和逐点标定。新增的符号约定只作用于观察。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}

def encode (x : Bool) : Dist := if x then .hi else .lo

def arrow : Dist → Sign
  | .lo => .pos
  | .hi => .neg

def spin (x : Bool) := arrow (encode x)

theorem encode_xor (x y : Bool) :
    encode (x ^^ y) = Dist.xor (encode x) (encode y) := by cases x <;> cases y <;> rfl

theorem arrow_mul (x y : Dist) :
    arrow (x.xor y) = arrow x * arrow y := by cases x <;> cases y <;> rfl

theorem coordinate (x : Dist) : (arrow x).toInt = x.toSign := by cases x <;> rfl

theorem spin_xor (x y : Bool) : spin (x ^^ y) = spin x * spin y := by
  rw [spin,encode_xor,arrow_mul]; rfl

theorem spin_inj {x y : Bool} : spin x = spin y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem spin_int (x y : Bool) :
    (spin (x ^^ y)).toInt = (encode x).toSign * (encode y).toSign := by
  rw [spin,coordinate,encode_xor,Dist.toSign_xor]

def reframe (f : S → Bool) (w : S → S → Bool) (i j : S) :=
  (f i ^^ w i j) ^^ f j

def turn (w : S → S → Bool) (r i j : S) := (w r i ^^ w i j) ^^ w j r

def Aligned (s : List S) (w v : S → S → Bool) :=
  ∃ f : S → Bool, ∀ i ∈ s, ∀ j ∈ s, reframe f w i j = v i j

theorem frame_alt (q : Alt w) : Alt (reframe f w) := by
  constructor
  · intro i; simp [reframe,q.diag]
  intro i j
  rw [reframe,reframe,q.symm i j]
  simp only [Bool.xor_left_comm,Bool.xor_comm]

theorem fixed (f : S → Bool) (w : S → S → Bool) (r i j : S) :
    turn (reframe f w) r i j = turn w r i j := by
  simp only [turn,reframe]
  simp only [Bool.xor_left_comm,Bool.xor_comm,xcancel]

theorem origin (q : Alt w) (r : S) : turn w r = reframe (w r) w := by
  funext i j
  rw [turn,reframe,q.symm j r]

theorem turn_alt (q : Alt w) (r : S) : Alt (turn w r) := by
  rw [origin q]; exact frame_alt q

theorem center_zero (q : Alt w) (r i : S) : turn w r r i = false := by
  rw [turn,q.diag,q.symm i r,Bool.false_xor,Bool.xor_self]


theorem frame_test (q : Alt w) (p : Alt v) (hr : r ∈ s) :
    Aligned s w v ↔ ∀ i ∈ s, ∀ j ∈ s, turn w r i j = turn v r i j := by
  constructor
  · rintro ⟨k,h⟩ i m j n
    rw [← fixed k w,turn,turn,h _ hr _ m,h _ m _ n,h _ n _ hr]
  intro h
  refine ⟨fun i => w r i ^^ v r i,fun i m j n => ?_⟩
  have z := h i m j n
  rw [origin q,origin p,reframe,reframe] at z
  have u := congrArg (fun b => (v r i ^^ b) ^^ v r j) z
  rw [reframe]
  simpa only [Bool.xor_left_comm,Bool.xor_comm,xcancel] using u

theorem aligned_symm (h : Aligned s w v) : Aligned s v w := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun i m j n => ?_⟩
  rw [reframe,← h i m j n,reframe]
  simp only [Bool.xor_left_comm,Bool.xor_comm,xcancel,Bool.xor_self,Bool.false_xor]

theorem aligned_turn (q : Alt w) (s : List S) (r : S) : Aligned s w (turn w r) :=
  ⟨w r,fun _ _ _ _ => by rw [origin q]⟩

theorem turn_twice (q : Alt w) (a b : S) : turn (turn w a) b = turn w b := by
  rw [origin q a]; funext i j; exact fixed _ _ _ _ _

end Xinghan.Marked.Compass
